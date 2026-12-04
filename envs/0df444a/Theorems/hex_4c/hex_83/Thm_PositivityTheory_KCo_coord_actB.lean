-- Prove2me | Theorems.hex_4c.hex_83.Thm_PositivityTheory_KCo_coord_actB
-- name    : PositivityTheory.KCo.coord_actB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:19.593279+00:00
-- url     : https://prove2.me/theorems/4c83a928-360f-54be-8294-15a85f3e1d47
-- title:
--   KCo: coord act B
-- statement:
--   The KCo construction uses the coord act B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/EqZeroOfLocW.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/EqZeroOfLocW.lean#L108-L119

import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Definitions.hex_e8.hex_64.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_EqZeroOfLocW
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.KCo.coord_actB (h : IsSec σ t sec) (g : UG (cA σ) JB) (g₀ : GL β (Fv F v))
    (hg : ((g : GL β (AE F E)) : Matrix β β (AE F E)).map (piW t) = g₀) (u : Matrix α β (AE F E)) :
    coord σ t JA JB (actB (cA σ) g u) =
      (ofM (toM (coord σ t JA JB u).1 * (g₀⁻¹).1), ofM (toM (coord σ t JA JB u).2 * (g₀.1)ᵀ)) := by sorry
