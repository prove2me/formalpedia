-- Prove2me | Theorems.hex_7b.hex_76.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_conj_mem_unip_of_mem_levi_f1eb4480e569
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_conj_mem_unip_of_mem_levi_f1eb4480e569
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:00:25.066164+00:00
-- url     : https://prove2.me/theorems/7b76e64d-578a-53db-a3df-64bc583f6237
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore conj mem unip of mem levi f1eb4480e569: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore conj mem unip of mem levi f1eb44
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore conj mem unip of mem levi f1eb4480e569 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore conj mem unip of mem levi f1eb4480e569 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanIwasawaMinimalParabolic.lean#L250-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanIwasawaMinimalParabolic.lean#L250-L255

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstAlongCocompactUniqueStages
import Definitions.hex_87.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanIwasawaMinimalParabolic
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_conj_mem_unip_of_mem_levi_f1eb4480e569 : ∀ (D : D7) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E),
    GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig V.gram X Y → ∀ (T : Finset (Fin m)),
    ∀ g ∈ levi D.sp.cm.sig V.gram X Y T, ∀ n ∈ unip D.sp.cm.sig V.gram X T,
      g * n * g⁻¹ ∈ unip D.sp.cm.sig V.gram X T := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«conj_mem_unip_of_mem_levi» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_conj_mem_unip_of_mem_levi_f1eb4480e569
