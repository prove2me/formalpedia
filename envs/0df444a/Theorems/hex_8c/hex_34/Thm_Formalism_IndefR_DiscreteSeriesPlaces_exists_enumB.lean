-- Prove2me | Theorems.hex_8c.hex_34.Thm_Formalism_IndefR_DiscreteSeriesPlaces_exists_enumB
-- name    : Formalism.IndefR.DiscreteSeriesPlaces.exists_enumB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:24.528454+00:00
-- url     : https://prove2.me/theorems/8c34695b-2fa8-5393-9aff-47b68fcf2c49
-- title:
--   Discrete Series Places: exists enum B
-- statement:
--   The Discrete Series Places construction uses the exists enum B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesParameterPos.lean#L76-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesParameterPos.lean#L76-L126

import Definitions.hex_0f.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Mathlib
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Matrix
open Formalism Formalism.IndefR Formalism.IndefR.DiscreteSeriesPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.DiscreteSeriesPlaces.exists_enumB (D : D7) (h : ℝ) (hN : D.NodeGap h) (τ : D.what₂.Tau) (n : ℕ) (hn : n = D.R.r) :
    ∃ (lam : Fin n → ℝ) (ε : Fin n → Bool), IsEnum (parB (tparRec D) 0 τ) lam ε ∧ Formalism.QuantumDeterminants.IsHCParam lam ∧
      Formalism.QuantumDeterminants.GapAtLeast ε lam h ∧ (Finset.univ.filter fun a => ε a = true).card = D.R.sigY0.1 ∧
      (Finset.univ.filter fun a => ε a = false).card = D.R.sigY0.2 := by sorry
