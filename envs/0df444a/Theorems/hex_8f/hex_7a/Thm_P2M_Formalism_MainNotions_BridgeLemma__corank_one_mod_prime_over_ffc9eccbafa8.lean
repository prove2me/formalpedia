-- Prove2me | Theorems.hex_8f.hex_7a.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_mod_prime_over_ffc9eccbafa8
-- name    : P2M_Formalism_MainNotions_BridgeLemma__corank_one_mod_prime_over_ffc9eccbafa8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:59:09.446431+00:00
-- url     : https://prove2.me/theorems/8f7a0d9c-f0cb-52bc-9e70-96e3040465e1
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  corank one mod prime over ffc9eccbafa8: P2 M Formalism Main Notions Bridge Lemma  corank one mod prime over ffc9eccbafa8
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  corank one mod prime over ffc9eccbafa8 construction uses the P2 M Formalism Main Notions Bridge Lemma  corank one mod prime over ffc9eccbafa8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeStructureOfDet.lean#L36-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeStructureOfDet.lean#L36-L100

import Definitions.hex_c3.hex_7e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InnerMemOneOfMemDualOrthLattice
import Definitions.hex_0a.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeStructureOfDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : Type} [AddCommGroup V] [Module D.host.E V] [Module (𝓞 D.host.E) V]
  [IsScalarTower (𝓞 D.host.E) D.host.E V] (h : V →ₗ⋆[D.host.E] V →ₗ[D.host.E] D.host.E)
  (M : Submodule (𝓞 D.host.E) V) (T : ℕ) (w₁ : V) (hw₁ : w₁ ∈ Formalism.HermitianLatticesTheory.dual h M)
  (hgen : ∀ w ∈ Formalism.HermitianLatticesTheory.dual h M, ∃ a : 𝓞 D.host.E, w + a • w₁ ∈ M)
  (hann : ∀ a : 𝓞 D.host.E, a • w₁ ∈ M ↔ ((T : ℕ) : 𝓞 D.host.E) ∣ a)
include hw₁ hgen hann

theorem P2M_Formalism_MainNotions_BridgeLemma__corank_one_mod_prime_over_ffc9eccbafa8 (p : Ideal (𝓞 D.host.F)) (hp : p.IsMaximal) (hTp : ((T : ℕ) : 𝓞 D.host.F) ∈ p) :
    eP h M p = 1 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«corank_one_mod_prime_over» := P2M_Formalism_MainNotions_BridgeLemma__corank_one_mod_prime_over_ffc9eccbafa8
