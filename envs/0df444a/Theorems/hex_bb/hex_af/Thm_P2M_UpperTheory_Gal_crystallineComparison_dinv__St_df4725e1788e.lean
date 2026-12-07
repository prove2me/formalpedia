-- Prove2me | Theorems.hex_bb.hex_af.Thm_P2M_UpperTheory_Gal_crystallineComparison_dinv__St_df4725e1788e
-- name    : P2M_UpperTheory_Gal_crystallineComparison_dinv__St_df4725e1788e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:33:30.236466+00:00
-- url     : https://prove2.me/theorems/bbaf3f04-5560-51b2-b0aa-114094aa973f
-- title:
--   P2 M Upper Theory Gal crystalline Comparison dinv  St df4725e1788e: P2 M Upper Theory Gal crystalline Comparison dinv  St df4725e1788e
-- statement:
--   The P2 M Upper Theory Gal crystalline Comparison dinv  St df4725e1788e construction uses the P2 M Upper Theory Gal crystalline Comparison dinv  St df4725e1788e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/GenericScale.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/GenericScale.lean#L23-L24

import Mathlib
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem P2M_UpperTheory_Gal_crystallineComparison_dinv__St_df4725e1788e {K : FinExt l} {LL : Type} [Field LL] [Algebra ℚ_[l] LL] {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V]
    [IsScalarTower ℚ_[l] LL V] (ρ : Representation LL ↥(GK K) V) : Dinv (σSt P K) ρ = Dst P ρ := by sorry

alias «UpperTheory».«Gal».«crystallineComparison».«dinv_σSt» := P2M_UpperTheory_Gal_crystallineComparison_dinv__St_df4725e1788e
