-- Prove2me | Theorems.hex_a5.hex_b3.Thm_P2M_GlobalTheory_ExpTan_exists_isDerivAt__98ff7e136dce
-- name    : P2M_GlobalTheory_ExpTan_exists_isDerivAt__98ff7e136dce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:49:16.28475+00:00
-- url     : https://prove2.me/theorems/a5b33785-a710-5ed0-b46f-eba0f56ad72a
-- title:
--   P2 M Global Theory Exp Tan exists is Deriv At  98ff7e136dce: P2 M Global Theory Exp Tan exists is Deriv At  98ff7e136dce
-- statement:
--   The P2 M Global Theory Exp Tan exists is Deriv At  98ff7e136dce construction uses the P2 M Global Theory Exp Tan exists is Deriv At  98ff7e136dce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtExponentialDerivativeBijectiveTangent.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtExponentialDerivativeBijectiveTangent.lean#L159-L162

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRepresents
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsDerivAtOfSurjective
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTan
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HolHom GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {D : DegPre ℂ} {y : Sp ℂ ⟶ Sp ℂ} {g : ℕ}
variable {H : Over (Sp ℂ)} [GrpObj H] {Φ : ∀ T, (T ⟶ H) ≃ GtPt D T} {e : (Fin g → ℂ) → (Over.mk y ⟶ H)}

theorem P2M_GlobalTheory_ExpTan_exists_isDerivAt__98ff7e136dce (hy : y = 𝟙 _) (hol : HolAt (fun z => (e z).left) 0) (w : Fin g → ℂ) :
    ∃ v : epsR ℂ ⟶ H, IsDerivAt (fun z => (e z).left) 0 w v.left := by sorry

alias «GlobalTheory».«ExpTan».«exists_isDerivAt'» := P2M_GlobalTheory_ExpTan_exists_isDerivAt__98ff7e136dce
