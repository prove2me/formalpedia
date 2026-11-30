-- Prove2me | Theorems.hex_75.hex_b9.Thm_Formalism_MainNotions_PrimeDegreeVariant_l1cSharp_of
-- name    : Formalism.MainNotions.PrimeDegreeVariant.l1cSharp_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:37:25.773333+00:00
-- url     : https://prove2.me/theorems/75b900fc-00dc-5e77-b0c8-11fe9fbd3c31
-- title:
--   Prime Degree Variant: l1c Sharp of
-- statement:
--   The Prime Degree Variant construction uses the l1c Sharp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1363-L1425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1363-L1425

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}

theorem Formalism.MainNotions.PrimeDegreeVariant.l1cSharp_of (Y : Prov D X) (hc : IdempotentCentral D) (h1 : Conclusion1 Y) (he : ExponentBlockSplitting Y) (hT : adm1_alt Y) (kap : ℝ)
    (hL : X.L1c0 kap) : SharpLatticeBound D kap := by sorry
