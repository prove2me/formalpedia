-- Prove2me | Theorems.hex_ce.hex_1c.Thm_Formalism_L2_KerInert_AdmGA_sd_of_OK
-- name    : Formalism.L2.KerInert.AdmGA.sd_of_OK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:07:22.325511+00:00
-- url     : https://prove2.me/theorems/ce1ca1ba-1954-5f16-8290-2b38277e350c
-- title:
--   Adm GA: sd of OK
-- statement:
--   The Adm GA construction uses the sd of OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L59-L67

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmGA
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E]

theorem Formalism.L2.KerInert.AdmGA.sd_of_OK (sp : Spaces R F E) {N n : ℕ} (h : N = n) {J : Matrix (Fin N) (Fin N) E} {a : 𝓞 E}
    {Lb : Submodule (𝓞 E) (Fin N → E)} {y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)} (hok : OK sp J a Lb y)
    (g : (Fin N → E) ≃ₗ[E] (Fin N → E)) (dt : (E ⊗[F] FiniteAdeleRing (𝓞 F) F)ˣ) :
    Even n ∧ IsSDLat E n (Formalism.L2.PairingIndexBounds.F.PtD.re (F := F) h
      (Formalism.L2.PairingIndexBounds.F.toStd (sp.cm.sig : E →+* E) J
        (Formalism.L2.PairingIndexBounds.F.compan (sp := sp) J a (Formalism.L2.PairingIndexBounds.F.latAd y Lb))) g dt).N := by sorry
