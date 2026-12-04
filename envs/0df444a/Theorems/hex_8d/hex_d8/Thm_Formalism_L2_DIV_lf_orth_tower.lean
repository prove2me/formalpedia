-- Prove2me | Theorems.hex_8d.hex_d8.Thm_Formalism_L2_DIV_lf_orth_tower
-- name    : Formalism.L2.DIV.lf_orth_tower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:43:18.739036+00:00
-- url     : https://prove2.me/theorems/8dd8a7ed-2b54-5d36-8e09-6ef9bd7e00c7
-- title:
--   DIV: lf orth tower
-- statement:
--   The DIV construction uses the lf orth tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean#L114-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean#L114-L142

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [StarRing K] {n a b d : ℕ}

theorem Formalism.L2.DIV.lf_orth_tower (H : Matrix (Fin n) (Fin n) K) (L : Matrix (Fin n) (Fin a) K) (Lp : Matrix (Fin a) (Fin n) K)
    (V : Matrix (Fin n) (Fin b) K) (Vp : Matrix (Fin b) (Fin n) K)
    (Z : Matrix (Fin b) (Fin d) K) (Q : Matrix (Fin d) (Fin b) K) (c : K) (hc : c ≠ 0)
    (b2 : Vᴴ * H * (1 - V * Vp) = 0) (c2 : Zᴴ * (c • (Vᴴ * H * V)) * (1 - Z * Q) = 0)
    (hd : L * Lp * V = V) :
    (Lp * (V * Z))ᴴ * (c • (Lᴴ * H * L)) * (1 - (Lp * (V * Z)) * (Q * Vp * L)) = 0 := by sorry
