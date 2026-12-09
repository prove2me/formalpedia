-- Prove2me | Theorems.hex_c9.hex_08.Thm_P2M_Formalism_L2_Ker_LocSys_mul__dcb08a319213
-- name    : P2M_Formalism_L2_Ker_LocSys_mul__dcb08a319213
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:33:21.160603+00:00
-- url     : https://prove2.me/theorems/c908fece-05a0-560e-83a6-b253904477e5
-- title:
--   P2 M Formalism L2 Ker Loc Sys mul  dcb08a319213: P2 M Formalism L2 Ker Loc Sys mul  dcb08a319213
-- statement:
--   The P2 M Formalism L2 Ker Loc Sys mul  dcb08a319213 construction uses the P2 M Formalism L2 Ker Loc Sys mul  dcb08a319213 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures.lean#L26-L31

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Definitions.hex_13.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_Formalism_L2_Ker_LocSys_mul__dcb08a319213 {A : Type} [CommGroup A] {l₁ l₂ : HeightOneSpectrum (𝓞 F) → Eˣ →* A} {R₁ R₂ R : Set (HeightOneSpectrum (𝓞 F))}
    (h₁ : LocSys l₁ R₁) (h₂ : LocSys l₂ R₂) (s₁ : R₁ ⊆ R) (s₂ : R₂ ⊆ R) : LocSys (fun v => l₁ v * l₂ v) R := by sorry

alias «Formalism».«L2».«Ker».«LocSys».«mul'» := P2M_Formalism_L2_Ker_LocSys_mul__dcb08a319213
