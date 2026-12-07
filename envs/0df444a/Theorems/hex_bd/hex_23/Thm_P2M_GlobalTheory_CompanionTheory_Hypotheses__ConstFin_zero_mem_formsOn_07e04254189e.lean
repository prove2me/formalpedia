-- Prove2me | Theorems.hex_bd.hex_23.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_zero_mem_formsOn_07e04254189e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_zero_mem_formsOn_07e04254189e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:29:36.21165+00:00
-- url     : https://prove2.me/theorems/bd234940-de45-55d8-823f-b536caf16b97
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Fin zero mem forms On 07e04254189e: P2 M Global Theory Companion Theory Hypotheses  Const Fin zero mem forms On 07e04254189e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Fin zero mem forms On 07e04254189e construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Fin zero mem forms On 07e04254189e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MemFormsOnOfMemSpan.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MemFormsOnOfMemSpan.lean#L106-L109

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_e8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfIsSmoothModerate
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionSmoothBounded
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstAlongCocompactUniqueStages
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdParEqFlag
import Definitions.hex_9b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicColumnsExtendWitt
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev
variable {D : D7}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {m : ℕ}
  {X Y : Matrix (Fin V.rank) (Fin m) D.host.E} {S : Finset (Fin m)} {U : Subgroup (GA D V)}
  {ε : D.what₂.Tau → Fin V.rank → Bool} {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
  {W : D.what₂.Tau → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]
  {ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ)} {c : D.what₂.Tau → ℕ → ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_zero_mem_formsOn_07e04254189e : (0 : GA D V → ℂ) ∈ formsOn θ V X Y S U ε fr ρ c := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstFin».«zero_mem_formsOn» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_zero_mem_formsOn_07e04254189e
