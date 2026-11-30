-- Prove2me | Theorems.hex_a6.hex_0e.Thm_QECDecodingHardness_AllThree_surfaceCodeXYZ_threeDM_answer_decoder
-- name    : QECDecodingHardness.AllThree.surfaceCodeXYZ_threeDM_answer_decoder
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:16:15.351556+00:00
-- url     : https://prove2.me/theorems/a60eff3b-1e80-5ba9-9e32-7dc9f69f5128
-- title:
--   SurfaceCodeXYZ: polynomial-time 3DM reduction with an answer decoder
-- statement:
--   This is the SurfaceCodeXYZ clause of Theorem 1 of Gu–Wang–Kubica, in the form used by the oracle-hardness glue lemma.
--
--   There is a map $g$ sending each three-dimensional matching instance $I$ (three classes of size $n$ and a cubic incidence table) to a decoding instance of the square surface code with general Pauli errors (support weight): a lattice size and a syndrome $\sigma$ on that fixed lattice. The map is computed by a polynomial-time multi-stack Turing machine from the 3DM encoding to the explicit encoding of the decoding instance (unary size, location and check inventories, both incidence tables, and the syndrome). There is also a Boolean test $D$ on answer words, computed in polynomial time, such that for every $I$ and every acceptable minimum-weight answer $a$ for $g(I)$ (an explicit minimum-support error, or the infeasibility flag),
--   $$D(a)=\mathrm{true}\iff I\text{ has a perfect three-dimensional matching}.$$
--
--   The test must be correct for every minimizing answer, including ties.
--
--   **Formalization Note** In the source, the decision version asks whether an error of weight at most $|\sigma|+m$ exists. Here the threshold is not given to $D$, so the construction must make it recoverable from the answer itself (for instance, $D$ may recompute the syndrome of the returned error from the lattice size implied by the answer length).
-- source:
--   Shouzhen (Bailey) Gu, Lily Wang, Aleksander Kubica, The color code, the surface code, and the transversal CNOT: NP-hardness of minimum-weight decoding, STOC 2027 submission #745 / arXiv:2603.22064, p.5, Theorem 1 and its proof (decision version: a perfect matching exists iff the minimum weight equals |sigma|+m)

import Definitions.hex_66.hex_a2.Def_QECDecodingHardness_AllThree_search_hardness

namespace QECDecodingHardness.AllThree
open PricingWithTips in
/-- SurfaceCodeXYZ clause of Theorem 1 in decoder form: a polynomial-time map from 3DM instances to
SurfaceCodeXYZ decoding instances, and a polynomial-time test on minimum-error answers that decides
the 3DM instance for every tie-breaking of the minimum. -/
theorem surfaceCodeXYZ_threeDM_answer_decoder :
    ∃ (g : ThreeDMInstance → DecodingInstance .surfaceCodeXYZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .surfaceCodeXYZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .surfaceCodeXYZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) := by sorry
end QECDecodingHardness.AllThree
