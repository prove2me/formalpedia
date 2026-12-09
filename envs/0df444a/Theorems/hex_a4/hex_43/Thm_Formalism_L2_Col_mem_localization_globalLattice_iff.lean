-- Prove2me | Theorems.hex_a4.hex_43.Thm_Formalism_L2_Col_mem_localization_globalLattice_iff
-- name    : Formalism.L2.Col.mem_localization_globalLattice_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:04:18.499927+00:00
-- url     : https://prove2.me/theorems/a4436cad-01ad-5e63-9f26-d78a941c22a3
-- title:
--   Col: mem localization global Lattice iff
-- statement:
--   The Col construction uses the mem localization global Lattice iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L36-L53

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}

theorem Formalism.L2.Col.mem_localization_globalLattice_iff (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Q : Pl E) (z : Fin n → E) :
    z ∈ localization₂ Q.asIdeal (Formalism.UG.CS.globLat x (stdLat E n)) ↔ ∀ i, IntAtA Q (pullV x z i) := by sorry
