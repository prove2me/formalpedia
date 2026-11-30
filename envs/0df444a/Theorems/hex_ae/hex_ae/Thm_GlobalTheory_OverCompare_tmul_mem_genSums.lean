-- Prove2me | Theorems.hex_ae.hex_ae.Thm_GlobalTheory_OverCompare_tmul_mem_genSums
-- name    : GlobalTheory.OverCompare.tmul_mem_genSums
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:07:56.807262+00:00
-- url     : https://prove2.me/theorems/aeaea74c-0c5a-5d33-9918-e5c6cd466e9b
-- title:
--   Over Compare: tmul mem gen Sums
-- statement:
--   The Over Compare construction uses the tmul mem gen Sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsGeneratorsMemCompletedLatticeIff.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsGeneratorsMemCompletedLatticeIff.lean#L27-L36

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_f1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsGeneratorsMemCompletedLatticeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.OverCompare

theorem GlobalTheory.OverCompare.tmul_mem_genSums {F E : Type} [Field F] [Field E] [Algebra F E] {k m : ℕ}
    (l : Fin m → Fin k → E) (R : Type) [CommRing R] [Algebra F R] (S₂ : Subring R)
    {x : Fin k → E} (hx : x ∈ Submodule.span ℤ (Set.range l)) {s : R} (hs : s ∈ S₂) :
    (fun i => x i ⊗ₜ[F] s) ∈ genSums F l R S₂ := by sorry
