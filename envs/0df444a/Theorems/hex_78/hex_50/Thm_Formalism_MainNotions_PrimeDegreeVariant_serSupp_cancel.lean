-- Prove2me | Theorems.hex_78.hex_50.Thm_Formalism_MainNotions_PrimeDegreeVariant_serSupp_cancel
-- name    : Formalism.MainNotions.PrimeDegreeVariant.serSupp_cancel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:38:31.209152+00:00
-- url     : https://prove2.me/theorems/78502576-0b6f-5d85-9b34-609f374ced09
-- title:
--   Prime Degree Variant: ser Supp cancel
-- statement:
--   The Prime Degree Variant construction uses the ser Supp cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L676-L699
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L676-L699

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

theorem Formalism.MainNotions.PrimeDegreeVariant.serSupp_cancel (D : D7) {V : Type} [AddCommGroup V] [Module ℂ V]
    (on : MonoidAlgebra ℂ (G0g D.nd) → Module.End ℂ V) (par : D.ntypes.Par → Submodule ℂ V)
    (lab : D.ntypes.Par → ∀ k : Fin 2, D.nd.PlG k → Polynomial (ZMod (D.host.g k))) (d : ℕ)
    (h : SerSupp D on par lab d) (σ' : D.ntypes.Par) (k : Fin 2) (v : D.nd.PlG k)
    (f : Polynomial (ZMod (D.host.g k))) (F : V) (hF : F ∈ par σ')
    (hne : on (Formalism.MainNotions.ArithmeticCylinders.atPlace D k v (D.ntypes.eSer k f)) F ≠ 0) : f = lab σ' k v := by sorry
