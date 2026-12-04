-- Prove2me | Theorems.hex_d3.hex_ea.Thm_GlobalTheory_GO_TupApx_isLattice_colSpan
-- name    : GlobalTheory.GO.TupApx.isLattice_colSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:53:55.449061+00:00
-- url     : https://prove2.me/theorems/d3eacafc-f123-5f45-9111-ca4dba29b6e3
-- title:
--   Tup Apx: is Lattice col Span
-- statement:
--   The Tup Apx construction uses the is Lattice col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGlobalLatticeLocalGiven.lean#L84-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsGlobalLatticeLocalGiven.lean#L84-L97

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_a5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGlobalLatticeLocalGiven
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

theorem GlobalTheory.GO.TupApx.isLattice_colSpan {A E : Type} [CommRing A] [Field E] [Algebra A E] {k : ℕ} (B : Matrix (Fin k) (Fin k) E)
    (hB : IsUnit B.det) : Submodule.IsLattice E (colSpan A B) := by sorry
