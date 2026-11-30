-- Prove2me | Theorems.hex_80.hex_2d.Thm_GlobalTheory_Mem_Chr_DetGroupModel_valAt_locF
-- name    : GlobalTheory.Mem.Chr.DetGroupModel.valAt_locF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:47:26.155129+00:00
-- url     : https://prove2.me/theorems/802d9578-e464-5640-be0a-8cc7d8b86fa1
-- title:
--   Det Group Model: val At loc F
-- statement:
--   The Det Group Model construction uses the val At loc F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DeterminantCharacterUnitaryApply.lean#L186-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DeterminantCharacterUnitaryApply.lean#L186-L198

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.DetGroupModel
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)

theorem GlobalTheory.Mem.Chr.DetGroupModel.valAt_locF (w : HeightOneSpectrum (𝓞 H.E)) (v : HeightOneSpectrum (𝓞 H.F)) (k : (H.F)ˣ) :
    open Classical in valAt w (locF H.F v k) = if w.under (𝓞 H.F) = v then w.valuation H.E ((k : H.F) : H.E) else 1 := by sorry
