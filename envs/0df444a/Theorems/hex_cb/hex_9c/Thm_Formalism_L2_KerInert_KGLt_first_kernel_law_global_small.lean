-- Prove2me | Theorems.hex_cb.hex_9c.Thm_Formalism_L2_KerInert_KGLt_first_kernel_law_global_small
-- name    : Formalism.L2.KerInert.KGLt.first_kernel_law_global_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T20:41:26.805574+00:00
-- url     : https://prove2.me/theorems/cb9c63ab-e56f-53c2-ae9f-166e373d2bcc
-- title:
--   KGLt: first kernel law global small
-- statement:
--   The KGLt construction uses the first kernel law global small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FirstKernelSmallOfFrameTwist.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FirstKernelSmallOfFrameTwist.lean#L124-L133

import Definitions.hex_e0.hex_85.Def_Formalism_LocalToGlobal_InertKernelTheory_TranslatesOfInertKernelAtPlace
import Definitions.hex_2b.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelLawGlobal
import Definitions.hex_52.hex_76.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K1RepresentativesLTOfDictionary
import Definitions.hex_9f.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelSmallOfFrameTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.KGLt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert.KG
variable {p : ℕ} [Fact p.Prime]
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]

theorem Formalism.L2.KerInert.KGLt.first_kernel_law_global_small : TranslatesOfInertKernelAtPlace := by sorry
