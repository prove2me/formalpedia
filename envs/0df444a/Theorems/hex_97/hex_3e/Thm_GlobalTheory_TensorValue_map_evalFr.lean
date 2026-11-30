-- Prove2me | Theorems.hex_97.hex_3e.Thm_GlobalTheory_TensorValue_map_evalFr
-- name    : GlobalTheory.TensorValue.map_evalFr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:07:50.25985+00:00
-- url     : https://prove2.me/theorems/973e7580-7eac-5cbe-be0f-e4830f4e21f9
-- title:
--   Tensor Value: map eval Fr
-- statement:
--   The Tensor Value construction uses the map eval Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L134-L141

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM

theorem GlobalTheory.TensorValue.map_evalFr {R S T : Type} [CommRing R] [CommRing S] {N : T → ℕ} (ψ : R →+* S)
    (P : MvPolynomial (FrVar N) R) (Y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) R) :
    ψ (evalFr P Y) = evalFr (map ψ P) (fun t => (Y t).map ψ) := by sorry
