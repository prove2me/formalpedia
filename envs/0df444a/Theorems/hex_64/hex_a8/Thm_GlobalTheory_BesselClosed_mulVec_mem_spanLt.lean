-- Prove2me | Theorems.hex_64.hex_a8.Thm_GlobalTheory_BesselClosed_mulVec_mem_spanLt
-- name    : GlobalTheory.BesselClosed.mulVec_mem_spanLt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:14:15.779493+00:00
-- url     : https://prove2.me/theorems/64a8658c-9979-5d50-baf5-ba7885a97ce0
-- title:
--   Bessel Closed: mul Vec mem span Lt
-- statement:
--   The Bessel Closed construction uses the mul Vec mem span Lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NEqAndIsClosed.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NEqAndIsClosed.lean#L37-L48

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Theorems.hex_04.hex_5c.Thm_GlobalTheory_BesselCompare_closure_prop
import Theorems.hex_cd.hex_9a.Thm_GlobalTheory_BesselCompare_hA_coeff
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselClosed
open GlobalTheory.BesselCompare (mt_mul mt_one hA_coeff closure_prop spanA)
variable {D : D7}
variable {B : HSp D} {ρ : ℕ} {e : Fin ρ → B.V}

theorem GlobalTheory.BesselClosed.mulVec_mem_spanLt {k : ℕ} (M : Matrix (Fin B.rank) (Fin B.rank) (AE D))
    (hM : ∀ l : Fin ρ, l.1 < k → M.mulVec (vecA B (e l)) - vecA B (e l) ∈ spanLt B e l.1)
    {v} (hv : v ∈ spanLt B e k) : M.mulVec v ∈ spanLt B e k := by sorry
