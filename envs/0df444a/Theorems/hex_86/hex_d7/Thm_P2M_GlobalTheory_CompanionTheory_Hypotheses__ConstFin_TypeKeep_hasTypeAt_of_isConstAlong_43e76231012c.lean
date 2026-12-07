-- Prove2me | Theorems.hex_86.hex_d7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_TypeKeep_hasTypeAt_of_isConstAlong_43e76231012c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_TypeKeep_hasTypeAt_of_isConstAlong_43e76231012c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:27:57.724223+00:00
-- url     : https://prove2.me/theorems/86d70f58-7b4e-5f46-b9f2-e960e54329a5
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Fin Type Keep has Type At of is Const Along 43e76231012c: P2 M Global Theory Companion Theory Hypotheses  Const Fin Type Keep has Type At of is Co
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Fin Type Keep has Type At of is Const Along 43e76231012c construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Fin Type Keep has Type At of is Const Along 43e76231012c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermParabolicKFinite.lean#L73-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermParabolicKFinite.lean#L73-L117

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_5f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RationalUnipotentLeParabolic
import Definitions.hex_1f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFinite
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.TypeKeep
open MeasureTheory GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_TypeKeep_hasTypeAt_of_isConstAlong_43e76231012c : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E), GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig V.gram X Y → ∀ S T : Finset (Fin m), S ⊆ T → ∀ (τ : D.what₂.Tau) (e : Fin V.rank → Bool) (P : Matrix (Fin V.rank) (Fin V.rank) ℂ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ (Formalism.REAL.KG e) W) (φ c : GA D V → ℂ), IsSmModOn D.sp.cm.sig V.gram (leftSub V X Y S : Set (GA D V)) φ → HasTypeAt θ V τ e P ρ φ → IsConstAlong D.sp.cm.sig V.gram X T φ c → HasTypeAt θ V τ e P ρ c := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstFin».«TypeKeep».«hasTypeAt_of_isConstAlong» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_TypeKeep_hasTypeAt_of_isConstAlong_43e76231012c
