-- Prove2me | Theorems.hex_4d.hex_b8.Thm_GlobalTheory_PdvKm_blockEmb_gdet
-- name    : GlobalTheory.PdvKm.blockEmb_gdet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:23:54.040901+00:00
-- url     : https://prove2.me/theorems/4db871ae-755f-5e8c-9b30-5fc47ee6af18
-- title:
--   Pdv Km: block Emb gdet
-- statement:
--   The Pdv Km construction uses the block Emb gdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L609-L614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L609-L614

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
open MvPolynomial
variable {K : Type} [Field K]

theorem GlobalTheory.PdvKm.blockEmb_gdet {ι : Type} {n : ℕ} (τ : ι) : Formalism.GradedWeylDivisibility.blockEmb K τ (gdet K n) = frDet K n τ := by sorry
