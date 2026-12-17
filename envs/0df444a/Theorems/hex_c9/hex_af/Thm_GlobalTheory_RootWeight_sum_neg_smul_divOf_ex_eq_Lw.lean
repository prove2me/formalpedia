-- Prove2me | Theorems.hex_c9.hex_af.Thm_GlobalTheory_RootWeight_sum_neg_smul_divOf_ex_eq_Lw
-- name    : GlobalTheory.RootWeight.sum_neg_smul_divOf_ex_eq_Lw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:03:02.088785+00:00
-- url     : https://prove2.me/theorems/c9afb88d-c54c-5c97-b57d-320a5caf37b8
-- title:
--   Root Weight: sum neg smul div Of ex eq Lw
-- statement:
--   The Root Weight construction uses the sum neg smul div Of ex eq Lw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedBoundaryDivisorSum.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedBoundaryDivisorSum.lean#L37-L53

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_84.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSum
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootWeight

theorem GlobalTheory.RootWeight.sum_neg_smul_divOf_ex_eq_Lw : ∀ {D : D7} (O : Setup D) (c : O.s.Comp) (la : D.what₂.Tau → Fin O.N → ℤ),
    ∑ x : DV.Rt D.what₂.Tau O.N, (-la x.1 x.2) • GlobalTheory.ShFam.Pad.divOf (O.Φ.C c) (O.ex x) = O.s.Lw O.L O.Φ c la := by sorry
