-- Prove2me | Theorems.hex_aa.hex_c2.Thm_GlobalTheory_TopLawSym_phiTop_target_sym
-- name    : GlobalTheory.TopLawSym.phiTop_target_sym
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:55:33.786689+00:00
-- url     : https://prove2.me/theorems/aac2cf4c-a937-5307-b1f1-ccb6b619fbbc
-- title:
--   Top Law Sym: phi Top target sym
-- statement:
--   The Top Law Sym construction uses the phi Top target sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiTopTargetSym.lean#L192-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiTopTargetSym.lean#L192-L200

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_f9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlkDetEqDB
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetSym
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep
noncomputable section
open GlobalTheory GlobalTheory.TopLawSym
open GlobalTheory.DatumLaw GlobalTheory.TwU

theorem GlobalTheory.TopLawSym.phiTop_target_sym : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (m2 : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), R.m = m2 + 2 → ((qOf P : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2 → ∀ (hP : P ∈ Pr.vGs) (j : GLint X.E (R.N R.m - 1) P) (h : redGL _ P j ∈ (rowTyG Ch (rPsymF Ch) ⟨P, hP⟩).H) (x : HomE X.E (R.N (m2 + 1) + cOf R (m2 + 1)) (R.N R.m - 1)), PhiTop Ch mu true m2 P (j.1.toLinearMap ∘ₗ x) * LocE.unitV (chiP Ch P (m2 + 1)) ((LinearEquiv.det j.1 : X.Eˣ) : X.E) = (((rowTyG Ch (rPsymF Ch) ⟨P, hP⟩).lam ⟨_, h⟩ : X.Kˣ) : X.K) * PhiTop Ch mu true m2 P x := by sorry
