-- Prove2me | Theorems.hex_aa.hex_6d.Thm_Formalism_L2_SG_TermOp_IdBlocks_oot_off_eq_zero
-- name    : Formalism.L2.SG.TermOp.IdBlocks.oot_off_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:20.456814+00:00
-- url     : https://prove2.me/theorems/aa6da5ee-cfbb-5ce2-be22-a11e3f07d0bc
-- title:
--   Id Blocks: oot off eq zero
-- statement:
--   The Id Blocks construction uses the oot off eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L896-L945
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L896-L945

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.TermOp.IdBlocks.oot_off_eq_zero (t : GTerm X u u' F0 F0' what₂ rows') (hΩ : IsSFund X.B.I (ROinf t) (FundOf t))
    (hOI : OOInt (Formalism.L2.SG.ProjRows.muInf X.B.I) (FundOf t) (X.Wu u) (X.Wu u') t.pt.1)
    (hHf : X.muH u Set.univ ≠ ⊤)
    (hS : ∀ s ∈ X.SinfU u, t.pt.1⁻¹ * s * t.pt.1 ∈ X.SinfU u' ∧
      X.psiInfU u' (t.pt.1⁻¹ * s * t.pt.1) = X.psiInfU u s)
    (hN : ∀ n ∈ X.NinfU u, t.pt.1⁻¹ * n * t.pt.1 ∈ X.NinfU u')
    (hne : ∀ T : X.Vpi u' →ₗ[ℂ] X.Vpi u, (∀ h ∈ ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf), ∀ x,
      T (X.piU u' (t.pt.1⁻¹ * h * t.pt.1) x) = X.piU u h (T x)) → T = 0)
    (hRc : (ROinf t).Countable) (hRm : ∀ a ∈ ROinf t, ∀ b ∈ ROinf t, a * b ∈ ROinf t)
    (hRi : ∀ a ∈ ROinf t, a⁻¹ ∈ ROinf t) (hRN : ROinf t ⊆ X.NinfU u) :
    OOt t = 0 := by sorry
