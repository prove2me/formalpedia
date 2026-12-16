-- Prove2me | Theorems.hex_d6.hex_43.Thm_GlobalTheory_ThetaOppParab_negSnd_dot_negSnd
-- name    : GlobalTheory.ThetaOppParab.negSnd_dot_negSnd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:21:08.316821+00:00
-- url     : https://prove2.me/theorems/d643ac09-56f0-5632-86ea-2eadb2eb4cc7
-- title:
--   Theta Opp Parab: neg Snd dot neg Snd
-- statement:
--   The Theta Opp Parab construction uses the neg Snd dot neg Snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicThetaSumDoubledWeilAntidiagonalInvariant.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicThetaSumDoubledWeilAntidiagonalInvariant.lean#L27-L28

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_a3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizerStatement
import Definitions.hex_e3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumDoubledWeilAntidiagonalInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaOppParab
variable {κ : Type}

theorem GlobalTheory.ThetaOppParab.negSnd_dot_negSnd {R : Type} [CommRing R] [Fintype κ] (x y : κ ⊕ κ → R) : negSnd x ⬝ᵥ negSnd y = x ⬝ᵥ y := by sorry
