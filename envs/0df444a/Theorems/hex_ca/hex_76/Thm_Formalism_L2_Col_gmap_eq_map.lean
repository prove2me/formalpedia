-- Prove2me | Theorems.hex_ca.hex_76.Thm_Formalism_L2_Col_gmap_eq_map
-- name    : Formalism.L2.Col.gmap_eq_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:50:52.648363+00:00
-- url     : https://prove2.me/theorems/ca76a2a6-f0c1-5aaa-8e0a-5edc751ed0ba
-- title:
--   Col: gmap eq map
-- statement:
--   The Col construction uses the gmap eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L30-L34

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] {n : ℕ}

theorem Formalism.L2.Col.gmap_eq_map (ga : Sp E n ≃ₗ[E] Sp E n) {R : Type} [CommRing R] [Algebra R E]
    (L : Submodule R (Sp E n)) :
    gmap ga L = L.map ((Matrix.mulVecLin ((toGLm E n ga : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)).restrictScalars R) := by sorry
