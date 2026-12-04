-- Prove2me | Theorems.hex_ab.hex_bb.Thm_Formalism_IndefR_Eqv_isMeasLevW_exists
-- name    : Formalism.IndefR.Eqv.isMeasLevW_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:48:13.608155+00:00
-- url     : https://prove2.me/theorems/abbbfc42-f23a-52ee-8c19-f0188d92f083
-- title:
--   Eqv: is Meas Lev W exists
-- statement:
--   The Eqv construction uses the is Meas Lev W exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasLev.lean#L46-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasLev.lean#L46-L136

import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
local notation "ρv" v => (Equiv.symm (Formalism.L2.Host.tauPl D)) v

theorem Formalism.IndefR.Eqv.isMeasLevW_exists
    (good : ∀ ρ : D.what₂.Tau, Measure (UpqT (V.sig (tauE D ρ)).1 (V.sig (tauE D ρ)).2) → Prop)
    (hgH : ∀ ρ m, good ρ m → m.IsHaarMeasure) (hex : ∀ ρ, ∃ m, good ρ m)
    (huq : ∀ ρ m m', good ρ m → good ρ m' → m' = m) (hS : V.SigOK)
    (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) (hK : IsLevelA V K) : ∃ μ, Lev.IsMeasLevW V K good μ := by sorry
