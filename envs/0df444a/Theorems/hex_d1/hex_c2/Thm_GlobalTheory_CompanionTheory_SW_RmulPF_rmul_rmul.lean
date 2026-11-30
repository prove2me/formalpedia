-- Prove2me | Theorems.hex_d1.hex_c2.Thm_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_rmul
-- name    : GlobalTheory.CompanionTheory.SW.RmulPF.rmul_rmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:15:18.495149+00:00
-- url     : https://prove2.me/theorems/d1c203a7-a335-571f-888e-eeddc9b3d611
-- title:
--   Rmul PF: rmul rmul
-- statement:
--   The Rmul PF construction uses the rmul rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RightMultiplicationEulerProduct.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RightMultiplicationEulerProduct.lean#L78-L82

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_5a.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RightMultiplicationEulerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RmulPF
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
  (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.SW.RmulPF.rmul_rmul {n M : ℕ} (X : Fin n → Fin M → R ⊗[F] E) (G G' : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :
    rmul R (rmul R X G) G' = rmul R X (G * G') := by sorry
