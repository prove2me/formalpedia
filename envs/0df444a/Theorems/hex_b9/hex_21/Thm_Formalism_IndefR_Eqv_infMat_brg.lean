-- Prove2me | Theorems.hex_b9.hex_21.Thm_Formalism_IndefR_Eqv_infMat_brg
-- name    : Formalism.IndefR.Eqv.infMat_brg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:32.744224+00:00
-- url     : https://prove2.me/theorems/b921ff55-106b-55cd-8eaa-975284df7a4a
-- title:
--   Eqv: inf Mat brg
-- statement:
--   The Eqv construction uses the inf Mat brg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasBrg.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasBrg.lean#L37-L50

import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_af.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasBrg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : UI.Frames D V)

theorem Formalism.IndefR.Eqv.infMat_brg (x : (UI.instV fr).GA) (ρ : D.what₂.Tau) :
    infMat D.sp.cm.sig V.gram (thetaC D ρ) (UI.brg fr x) =
      fr.P (Formalism.L2.Host.tauPl D ρ) * uM fr x (Formalism.L2.Host.tauPl D ρ) * (fr.P (Formalism.L2.Host.tauPl D ρ))⁻¹ := by sorry
