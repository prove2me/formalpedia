-- Prove2me | Theorems.hex_9b.hex_61.Thm_GlobalTheory_SwapShear_shM_mulVec
-- name    : GlobalTheory.SwapShear.shM_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:30:18.466902+00:00
-- url     : https://prove2.me/theorems/9b61529a-da17-5d69-a3f6-6c8e3fb9c409
-- title:
--   Swap Shear: sh M mul Vec
-- statement:
--   The Swap Shear construction uses the sh M mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleFirst.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleFirst.lean#L40-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_70.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdapted
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
import Definitions.hex_c8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.SwapShear
open GlobalTheory.LeviPlane
variable {R : Type} [CommRing R] (c : R →+* R) {n : ℕ}

theorem GlobalTheory.SwapShear.shM_mulVec (J : Matrix (Fin n) (Fin n) R) (P Q : Fin n → R) (t : R) (u : Fin n → R) :
    shM c J P Q t *ᵥ u = u + (t * fm c J u Q) • P + (c t * fm c J u P) • Q := by sorry
