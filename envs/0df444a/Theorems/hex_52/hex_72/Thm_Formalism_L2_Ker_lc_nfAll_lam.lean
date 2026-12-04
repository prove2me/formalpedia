-- Prove2me | Theorems.hex_52.hex_72.Thm_Formalism_L2_Ker_lc_nfAll_lam
-- name    : Formalism.L2.Ker.lc_nfAll_lam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:41.153707+00:00
-- url     : https://prove2.me/theorems/52726417-5d52-5adb-af54-40ff398278a4
-- title:
--   Ker: lc nf All lam
-- statement:
--   The Ker construction uses the lc nf All lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L409-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L409-L411

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}

theorem Formalism.L2.Ker.lc_nfAll_lam : nfAll ((D.fm u).lam D.R.m) = nfAll (lamTr D u) := by sorry
