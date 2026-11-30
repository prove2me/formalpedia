-- Prove2me | Theorems.hex_bc.hex_e6.Thm_QECDecodingHardness_AllThree_npOracleHard_of_threeDM_answer_decoder
-- name    : QECDecodingHardness.AllThree.npOracleHard_of_threeDM_answer_decoder
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:16:17.544525+00:00
-- url     : https://prove2.me/theorems/bce643d1-1242-4725-adf3-15ba33b10de1
-- title:
--   Oracle search hardness from a 3DM reduction with an answer-only decoder
-- statement:
--   Let $T$ be an encoded search task: queries $q$ with a binary encoding, and a relation saying which answer words $a\in\{0,1\}^*$ are acceptable for $q$. Suppose
--
--   1. $T$ is total: every query has at least one acceptable answer;
--   2. there is a map $g$ from three-dimensional matching (3DM) instances to queries of $T$, computed by a polynomial-time multi-stack Turing machine from the standard 3DM encoding (unary size followed by the cubic incidence table) to the encoding of $g(I)$;
--   3. there is a Boolean test $D$ on answer words, computed by a polynomial-time multi-stack Turing machine, such that for every 3DM instance $I$ and every acceptable answer $a$ for $g(I)$,
--   $$D(a)=\mathrm{true}\iff I\text{ has a perfect three-dimensional matching}.$$
--
--   Then $T$ is NP-hard in the oracle sense of `NPOracleHard`: every polynomially verifiable language $L$ is decided by polynomial-time preprocessing, one oracle call returning any acceptable answer, and polynomial-time postprocessing.
--
--   This is the complexity-theoretic glue in the proof of Theorem 1: the preprocessing is the platform's polynomial-time reduction from $L$ to 3DM followed by $g$, and the postprocessing discards the original input and applies $D$ to the oracle answer.
--
--   **Formalization Note** The test $D$ sees only the oracle answer, not the original input; the postprocessing machine first strips the input part of the paired encoding with a finite transducer.
-- source:
--   Shouzhen (Bailey) Gu, Lily Wang, Aleksander Kubica, The color code, the surface code, and the transversal CNOT: NP-hardness of minimum-weight decoding, STOC 2027 submission #745 / arXiv:2603.22064, p.5, Theorem 1 and its proof (decision version: a perfect matching exists iff the minimum weight equals |sigma|+m)

import Definitions.hex_66.hex_a2.Def_QECDecodingHardness_AllThree_search_hardness

namespace QECDecodingHardness.AllThree
open PricingWithTips in
/-- If a search task is total, and 3DM instances map in polynomial time to queries such that
some polynomial-time test `D` applied to any accepted oracle answer decides the 3DM instance,
then the search task is NP-oracle-hard. -/
theorem npOracleHard_of_threeDM_answer_decoder (T : EncodedSearchTask)
    (htot : ∀ q : T.Query, ∃ a, T.accepts q a)
    (g : ThreeDMInstance → T.Query)
    (hg : Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance T.encode g))
    (D : List Bool → Bool)
    (hD : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun b : Bool => [b]) D))
    (hcorr : ∀ (I : ThreeDMInstance) (a : List Bool), T.accepts (g I) a →
      (D a = true ↔ ThreeDMYes I)) :
    NPOracleHard T := by sorry
end QECDecodingHardness.AllThree
