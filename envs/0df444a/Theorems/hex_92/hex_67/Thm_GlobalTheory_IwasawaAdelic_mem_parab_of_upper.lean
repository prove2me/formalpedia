-- Prove2me | Theorems.hex_92.hex_67.Thm_GlobalTheory_IwasawaAdelic_mem_parab_of_upper
-- name    : GlobalTheory.IwasawaAdelic.mem_parab_of_upper
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:11:57.893889+00:00
-- url     : https://prove2.me/theorems/9267ecc8-6a4e-58cf-b526-af4c76b24e4e
-- title:
--   Iwasawa Adelic: mem parab of upper
-- statement:
--   The Iwasawa Adelic construction uses the mem parab of upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLIwasawaDecompositionStandardParabolic.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLIwasawaDecompositionStandardParabolic.lean#L46-L51

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_79.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsQr
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open Matrix
open GlobalTheory GlobalTheory.IwasawaAdelic

theorem GlobalTheory.IwasawaAdelic.mem_parab_of_upper {R : Type} [CommRing R] {c N : ℕ} (n : Fin c → ℕ) (h : ∑ i, n i = N)
    (b : GL (Fin N) R) (hb : (b : Matrix (Fin N) (Fin N) R).BlockTriangular id) :
    b ∈ parab R (stdBlocks n h) := by sorry
