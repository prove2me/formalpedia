-- Prove2me | Theorems.hex_9c.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_zero__48774387d9e2
-- name    : P2M_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_zero__48774387d9e2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:12:03.883507+00:00
-- url     : https://prove2.me/theorems/9c8acf20-a3a9-523f-b9b9-9d1643c76d01
-- title:
--   P2 M Global Theory Companion Theory SW Rmul PF rmul zero  48774387d9e2: P2 M Global Theory Companion Theory SW Rmul PF rmul zero  48774387d9e2
-- statement:
--   The P2 M Global Theory Companion Theory SW Rmul PF rmul zero  48774387d9e2 construction uses the P2 M Global Theory Companion Theory SW Rmul PF rmul zero  48774387d9e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RightMultiplicationEulerProduct.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RightMultiplicationEulerProduct.lean#L88-L91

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

theorem P2M_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_zero__48774387d9e2 {n M : ℕ} (G : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :
    rmul R (0 : Fin n → Fin M → R ⊗[F] E) G = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«RmulPF».«rmul_zero'» := P2M_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_zero__48774387d9e2
