-- Prove2me | Theorems.hex_8d.hex_6d.Thm_GlobalTheory_RunIn_Check_mem_of_modelBase
-- name    : GlobalTheory.RunIn.Check.mem_of_modelBase
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:44:40.47714+00:00
-- url     : https://prove2.me/theorems/8d6d7d22-143d-59be-bd72-d09f159b8560
-- title:
--   Check: mem of model Base
-- statement:
--   The Check construction uses the mem of model Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L72-L79

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}

theorem GlobalTheory.RunIn.Check.mem_of_modelBase {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {r g : ℕ} {ty : Fin g → (E →+* ℂ)} {σ' : KA l →+* ℂ}
    {F : FamilyUnif Xo σ' ty} {M : ModelsOf F r} (hM : ModelBase M) (hA : l.A ∣ l.M) (k : Fin F.n)
    (γ : GL (Fin r) E) (hγ : IsUStab (M.X k).Gm (M.X k).Λ γ)
    (h : ∀ x ∈ (M.X k).Λ, ∃ y ∈ (M.X k).Λ, Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) x - x = (l.M : E) • y) :
    γ ∈ (M.X k).Γ := by sorry
