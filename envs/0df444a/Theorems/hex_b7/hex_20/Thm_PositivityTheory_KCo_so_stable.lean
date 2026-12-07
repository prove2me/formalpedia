-- Prove2me | Theorems.hex_b7.hex_20.Thm_PositivityTheory_KCo_so_stable
-- name    : PositivityTheory.KCo.so_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:57:57.178663+00:00
-- url     : https://prove2.me/theorems/b720d7cc-d192-5b71-b6ad-e2b00f5507a5
-- title:
--   KCo: so stable
-- statement:
--   The KCo construction uses the so stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/SoStatement.lean#L138-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/SoStatement.lean#L138-L189

import Definitions.hex_75.hex_fc.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_CompFinLiftE
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open Filter Topology NumberField IsDedekindDomain Matrix GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  GlobalTheory.CompanionTheory.Ar.RT.Move GlobalTheory.LatVac
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField Classical.propDecidable
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.KCo.so_stable (h : IsCMExt F E σ) (hψ : IsStd ψ) (hX : X.J.det ≠ 0) (hW : W.J.det ≠ 0) (hM : M.IsGood ψ) {om : Rep σ X W}
    (hS : IsSplitting (adeleClass F) ψ M.co (actAB (cA σ)) om) (t : E →ₐ[F] Fv F v) (γ) :
    ∀ Φ ∈ M.So ψ t, om γ Φ ∈ M.So ψ t := by sorry
