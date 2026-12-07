-- Prove2me | Theorems.hex_b3.hex_b1.Thm_GlobalTheory_IwArchLine_form_map_inclR
-- name    : GlobalTheory.IwArchLine.form_map_inclR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:02:28.324609+00:00
-- url     : https://prove2.me/theorems/b3b19b5e-92ea-5cc7-9a25-9526bfead3d0
-- title:
--   Iw Arch Line: form map incl R
-- statement:
--   The Iw Arch Line construction uses the form map incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanIwasawaMajorantFrame.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanIwasawaMajorantFrame.lean#L13-L21

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicColumnsRingIsoComplex
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIwasawaMajorantFrame
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open Formalism.UG (cT bc)
open GlobalTheory GlobalTheory.IwArchLine

theorem GlobalTheory.IwArchLine.form_map_inclR {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) {m k l : Type} [Fintype m] (M : Matrix m k E) (J : Matrix m m E) (N : Matrix m l E) :
    cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ) (M.map (inclR (F := F) R)) * J.map (inclR (F := F) R) * N.map (inclR (F := F) R) =
      (cT (σ : E →+* E) M * J * N).map (inclR (F := F) R) := by sorry
