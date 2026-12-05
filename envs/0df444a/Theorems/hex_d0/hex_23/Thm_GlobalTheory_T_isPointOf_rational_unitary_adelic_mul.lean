-- Prove2me | Theorems.hex_d0.hex_23.Thm_GlobalTheory_T_isPointOf_rational_unitary_adelic_mul
-- name    : GlobalTheory.T.isPointOf_rational_unitary_adelic_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:46:13.899285+00:00
-- url     : https://prove2.me/theorems/d0230738-e5fa-5f21-a388-c6f7720dba33
-- title:
--   T: is Point Of rational unitary adelic mul
-- statement:
--   The T construction uses the is Point Of rational unitary adelic mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPointOfRationalUnitaryAdelicMulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPointOfRationalUnitaryAdelicMulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPointOf_rational_unitary_adelic_mul : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) (ST SG Q : Finset (HeightOneSpectrum (𝓞 E))) (γ : UF E n) (g : GL (Fin n) (AfE F E)) (p : DecoF E n ST SG Q), IsPtOf hc g p → IsPtOf hc (ratAd F γ * g) (((γ, 1, 1) : UF E n × GLG E n SG × GLQ E n Q) • p) := by sorry
