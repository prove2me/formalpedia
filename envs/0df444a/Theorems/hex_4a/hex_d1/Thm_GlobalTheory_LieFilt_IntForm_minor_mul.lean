-- Prove2me | Theorems.hex_4a.hex_d1.Thm_GlobalTheory_LieFilt_IntForm_minor_mul
-- name    : GlobalTheory.LieFilt.IntForm.minor_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:41:08.796099+00:00
-- url     : https://prove2.me/theorems/4ad1298e-f31a-5da4-980c-023064bd9015
-- title:
--   Int Form: minor mul
-- statement:
--   The Int Form construction uses the minor mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRegularAdaptedLocal.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRegularAdaptedLocal.lean#L104-L117

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_e6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocal
import Theorems.hex_e2.hex_55.Thm_GlobalTheory_FlagZ_minor_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
open GlobalTheory GlobalTheory.LieFilt GlobalTheory.LieFilt.IntForm
variable {κ : Type} [Fintype κ] (bl : κ → ℕ)

theorem GlobalTheory.LieFilt.IntForm.minor_mul {R : Type} [CommRing R] {g : ℕ} (w : κ ≃ Fin g) (k : ℕ) (P : Matrix (Fin g) κ R) {N : Matrix κ κ R}
    (hN : BlockUni bl N) : minor bl w k (P * N) = minor bl w k P := by sorry
