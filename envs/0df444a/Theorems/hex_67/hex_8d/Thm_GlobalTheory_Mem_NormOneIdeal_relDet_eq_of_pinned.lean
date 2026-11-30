-- Prove2me | Theorems.hex_67.hex_8d.Thm_GlobalTheory_Mem_NormOneIdeal_relDet_eq_of_pinned
-- name    : GlobalTheory.Mem.NormOneIdeal.relDet_eq_of_pinned
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:50:51.732576+00:00
-- url     : https://prove2.me/theorems/678ddacc-f872-5ce1-9e65-a8a1ea473db2
-- title:
--   Norm One Ideal: rel Det eq of pinned
-- statement:
--   The Norm One Ideal construction uses the rel Det eq of pinned property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelDetAdelicOfPinned.lean#L564-L585
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelDetAdelicOfPinned.lean#L564-L585

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormOneIdeal
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Herm Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mem.NormOneIdeal.relDet_eq_of_pinned (D : D7) (idl : D.Dt ⧸ D.UO → IdE D) (hp : RelDetPinned D idl)
    (hc : Formalism.BasicNotions.CMData D.host.F D.host.E) (dt : unitaryOneFiniteAdeles hc →* D.Dt)
    (hker : ∀ x : unitaryOneFiniteAdeles hc, dt x = 1 → (x : GL (Fin 1) (D.host.E ⊗[D.host.F] Af D.host.F)) ∈ IntegralUnitGroup hc)
    (hUO : D.UO = ((IntegralUnitGroup hc).subgroupOf (unitaryOneFiniteAdeles hc)).map dt)
    (hrat : ∀ (z : unitary D.host.E) (x : unitaryOneFiniteAdeles hc),
      Matrix.GeneralLinearGroup.det (x : GL (Fin 1) (D.host.E ⊗[D.host.F] Af D.host.F)) = unitaryOneRationalAdele D.host.F z →
      D.e1Dt z = dt x)
    {N : ℕ} (L L' : SDLat D.host.E N) (g : GL (Fin N) (D.host.E ⊗[D.host.F] Af D.host.F)) (x : unitaryOneFiniteAdeles hc)
    (hg : Carries g L.1 L'.1) (hx : IsDetOf hc x g) : D.relDet N L L' = QuotientGroup.mk (dt x) := by sorry
