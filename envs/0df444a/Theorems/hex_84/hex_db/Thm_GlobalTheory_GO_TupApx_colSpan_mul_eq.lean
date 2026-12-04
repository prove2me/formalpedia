-- Prove2me | Theorems.hex_84.hex_db.Thm_GlobalTheory_GO_TupApx_colSpan_mul_eq
-- name    : GlobalTheory.GO.TupApx.colSpan_mul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:07:31.067256+00:00
-- url     : https://prove2.me/theorems/84dbfcf3-4fed-564e-af70-ff8c30b5ace3
-- title:
--   Tup Apx: col Span mul eq
-- statement:
--   The Tup Apx construction uses the col Span mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGlobalLatticeLocalGiven.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGlobalLatticeLocalGiven.lean#L77-L82

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_a5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGlobalLatticeLocalGiven
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO
open GlobalTheory.GO.TupApx
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

theorem GlobalTheory.GO.TupApx.colSpan_mul_eq {k : ℕ} (g : Matrix (Fin k) (Fin k) K) (u : Matrix (Fin k) (Fin k) R) (hu : IsUnit u.det) :
    colSpan R (g * u.map (algebraMap R K)) = colSpan R g := by sorry
