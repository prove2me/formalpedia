-- Prove2me | Theorems.hex_d8.hex_01.Thm_GlobalTheory_LowFilt_IsoSat_exists_isotropic_vector
-- name    : GlobalTheory.LowFilt.IsoSat.exists_isotropic_vector
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:08:10.239316+00:00
-- url     : https://prove2.me/theorems/d801499f-5db2-52e9-9476-46bde90de92c
-- title:
--   Iso Sat: exists isotropic vector
-- statement:
--   The Iso Sat construction uses the exists isotropic vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicSaturatedSubmoduleOfFinrankLe.lean#L17-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicSaturatedSubmoduleOfFinrankLe.lean#L17-L55

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturated
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
import Definitions.hex_fe.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedSubmoduleOfFinrankLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt GlobalTheory.LowFilt.IsoSat
open ReciprocityTheory.ChartRestriction.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.IsoSat.exists_isotropic_vector (D : Datum H) (hp : 1 ≤ D.p) (hq : 1 ≤ D.q) :
    ∃ x : D.La, x ≠ 0 ∧ ∀ a : 𝓞 E, D.EF (a • x) x = 0 := by sorry
