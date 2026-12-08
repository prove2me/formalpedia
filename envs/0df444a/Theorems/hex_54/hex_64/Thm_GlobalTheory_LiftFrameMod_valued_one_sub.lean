-- Prove2me | Theorems.hex_54.hex_64.Thm_GlobalTheory_LiftFrameMod_valued_one_sub
-- name    : GlobalTheory.LiftFrameMod.valued_one_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:40:34.809728+00:00
-- url     : https://prove2.me/theorems/5464b530-c7fb-5b52-b9a2-abfd79554a4d
-- title:
--   Lift Frame Mod: valued one sub
-- statement:
--   The Lift Frame Mod construction uses the valued one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLatticeFrameLiftingSpanningVectorsMod.lean#L181-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLatticeFrameLiftingSpanningVectorsMod.lean#L181-L189

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsMod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftFrameMod
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices

theorem GlobalTheory.LiftFrameMod.valued_one_sub {D : D7} {g : ℕ} {a e : Ef D} (ha : a ∈ OA D)
    (he1 : ∀ Q : Pl D.host.E, (g : 𝓞 D.host.E) ∈ Q.asIdeal → cpt Q e = 1)
    (he0 : ∀ Q : Pl D.host.E, (g : 𝓞 D.host.E) ∉ Q.asIdeal → cpt Q e = 0) (Q : Pl D.host.E) :
    Valued.v (cpt Q (1 - e * g * a)) = 1 := by sorry
