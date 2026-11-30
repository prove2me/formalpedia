-- Prove2me | Theorems.hex_7d.hex_aa.Thm_P2M_LateralTheory_EtaleFoundations_AWLeib_leib__661b4292dc1f
-- name    : P2M_LateralTheory_EtaleFoundations_AWLeib_leib__661b4292dc1f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:48:13.315118+00:00
-- url     : https://prove2.me/theorems/7daadeea-8950-46a6-84f6-dd927f86b249
-- title:
--   P2 M Lateral Theory Etale Foundations AWLeib leib  661b4292dc1f: P2 M Lateral Theory Etale Foundations AWLeib leib  661b4292dc1f
-- statement:
--   The P2 M Lateral Theory Etale Foundations AWLeib leib  661b4292dc1f construction uses the P2 M Lateral Theory Etale Foundations AWLeib leib  661b4292dc1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupLeibnizOfPairing.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupLeibnizOfPairing.lean#L37-L41

import Definitions.hex_61.hex_6e.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibniz
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AWLeib
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_AWLeib_leib__661b4292dc1f {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (s t w s' t' w' : ℤ) (h : s + t = w) (hs : s + 1 = s')
    (ht : t + 1 = t') (hw : w + 1 = w') (a : Sec (I.X s) U) (b : Sec (J.X t) U) :
    Sec.map (K.d w w') (μ.mul U s t w h a b) = μ.mul U s' t w' (by omega) (Sec.map (I.d s s') a) b +
      s.negOnePow • μ.mul U s t' w' (by omega) a (Sec.map (J.d t t') b) := by sorry

alias «LateralTheory».«EtaleFoundations».«AWLeib».«leib'» := P2M_LateralTheory_EtaleFoundations_AWLeib_leib__661b4292dc1f
