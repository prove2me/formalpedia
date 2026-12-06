-- Prove2me | Theorems.hex_58.hex_01.Thm_GlobalTheory_T_splitPrimeDepthDataExistsAtPoints_proof
-- name    : GlobalTheory.T.splitPrimeDepthDataExistsAtPoints_proof
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:19:03.779486+00:00
-- url     : https://prove2.me/theorems/58013acf-4d5f-5d05-b049-8aa3c82c9a60
-- title:
--   T: split Prime Depth Data Exists At Points proof
-- statement:
--   The T construction uses the split Prime Depth Data Exists At Points proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitPrimeDepthDataExistsAtPointsProofStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitPrimeDepthDataExistsAtPointsProofStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthDataExistsAtPointsProof
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_c5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthDataExistsAtPointsProofStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.splitPrimeDepthDataExistsAtPoints_proof : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], PkgSplitSt Xo c := by sorry
