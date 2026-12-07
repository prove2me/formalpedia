-- Prove2me | Theorems.hex_86.hex_d5.Thm_GlobalTheory_SuppOutQ_read_shift
-- name    : GlobalTheory.SuppOutQ.read_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:27:50.067483+00:00
-- url     : https://prove2.me/theorems/86d55c42-f495-57c8-9e77-6132d27d846f
-- title:
--   Supp Out Q: read shift
-- statement:
--   The Supp Out Q construction uses the read shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLocalIdealNotMem.lean#L145-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLocalIdealNotMem.lean#L145-L161

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAIdeleUnitIntegralIdentity
import Definitions.hex_3c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
import Definitions.hex_e9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocalIdealNotMem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open scoped Classical
open scoped GlobalTheory.VacAny
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.SuppOutQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.SuppOutQ.read_shift (σ : E →ₐ[F] E) (hcc : ∀ z : AE F E, cA σ (cA σ z) = z) {n d : ℕ} (JX : Matrix (Fin n) (Fin n) E)
    (JW : Matrix (Fin d) (Fin d) E) (y u : Fin n → E) (x' w : Fin d → E) (e : AF F) (l : AE F E) :
    (∑ i, ∑ j, cA σ ((e • (cA σ l • Matrix.vecMulVec (incV F y) (incV F x'))) i j) *
      incV F (fun k => σ ((JX *ᵥ fun k => σ (u k)) k)) i * incV F (fun k => σ ((JW *ᵥ fun k => σ (w k)) k)) j) =
      e • l * inclR (F := F) (AF F) (σ (form σ JX y u)) * inclR (F := F) (AF F) (σ (form σ JW x' w)) := by sorry
