-- Prove2me | Theorems.hex_c6.hex_b4.Thm_P2M_GlobalTheory_CongProd_intAtA_sum__3b419225ebaa
-- name    : P2M_GlobalTheory_CongProd_intAtA_sum__3b419225ebaa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:35.673491+00:00
-- url     : https://prove2.me/theorems/c6b4d2e5-7a13-51db-8341-f4b82c912e7f
-- title:
--   P2 M Global Theory Cong Prod int At A sum  3b419225ebaa: P2 M Global Theory Cong Prod int At A sum  3b419225ebaa
-- statement:
--   The P2 M Global Theory Cong Prod int At A sum  3b419225ebaa construction uses the P2 M Global Theory Cong Prod int At A sum  3b419225ebaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicMatrixCongruentOneAtPrimeMulOfBoth.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicMatrixCongruentOneAtPrimeMulOfBoth.lean#L44-L51

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_4b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBoth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CongProd
open _root_.Formalism.L2.Col GlobalTheory.TwU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {P : HeightOneSpectrum (𝓞 E)}

theorem P2M_GlobalTheory_CongProd_intAtA_sum__3b419225ebaa {ι : Type} (s : Finset ι) (f : ι → E ⊗[F] FiniteAdeleRing (𝓞 F) F)
    (h : ∀ i ∈ s, IntAtA (F := F) P (f i)) : IntAtA (F := F) P (∑ i ∈ s, f i) := by sorry

alias «GlobalTheory».«CongProd».«intAtA_sum₁» := P2M_GlobalTheory_CongProd_intAtA_sum__3b419225ebaa
