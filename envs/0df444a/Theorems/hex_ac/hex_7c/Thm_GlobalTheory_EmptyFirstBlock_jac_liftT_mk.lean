-- Prove2me | Theorems.hex_ac.hex_7c.Thm_GlobalTheory_EmptyFirstBlock_jac_liftT_mk
-- name    : GlobalTheory.EmptyFirstBlock.jac_liftT_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:30.352409+00:00
-- url     : https://prove2.me/theorems/ac7c26ff-b323-5474-bb04-dfa20037a5ff
-- title:
--   Empty First Block: jac lift T mk
-- statement:
--   The Empty First Block construction uses the jac lift T mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSphericalTwistOfJacquetConstituentEmptyBlock.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSphericalTwistOfJacquetConstituentEmptyBlock.lean#L108-L111

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_fe.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfJacquetConstituentEmptyBlock
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.EmptyFirstBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {t : ℕ} {c : Bool → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.EmptyFirstBlock.jac_liftT_mk (f : (Σ j, Fin (c j)) ≃ Fin t) (hc : c false = 0)
    (π : Representation ℂ (GL (Fin t) k) W) (h : GL (Fin t) k) (w : W) :
    SmGL.jac f π (liftT f hc h) (Submodule.Quotient.mk w) = Submodule.Quotient.mk (π h w) := by sorry
