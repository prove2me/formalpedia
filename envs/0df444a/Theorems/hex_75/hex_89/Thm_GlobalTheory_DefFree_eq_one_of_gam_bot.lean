-- Prove2me | Theorems.hex_75.hex_89.Thm_GlobalTheory_DefFree_eq_one_of_gam_bot
-- name    : GlobalTheory.DefFree.eq_one_of_gam_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:17:12.133545+00:00
-- url     : https://prove2.me/theorems/758957be-569e-56d2-a98a-e08f6dec10df
-- title:
--   Def Free: eq one of gam bot
-- statement:
--   The Def Free construction uses the eq one of gam bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMultiplicityMapPrescribedValueDefinite.lean#L62-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMultiplicityMapPrescribedValueDefinite.lean#L62-L106

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_a5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefFree

theorem GlobalTheory.DefFree.eq_one_of_gam_bot {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    {n : ℕ} {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {K : Subgroup (GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))}
    (hG : ∀ c₀ : Cl hc J K, Gam c₀ = ⊥) (x u : UA hc J) (hu : u ∈ UQ hc J)
    (hk : ((x⁻¹ * u * x : UA hc J) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ K) : u = 1 := by sorry
