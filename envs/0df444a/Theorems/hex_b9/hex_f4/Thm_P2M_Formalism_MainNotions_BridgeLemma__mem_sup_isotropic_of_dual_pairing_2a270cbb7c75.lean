-- Prove2me | Theorems.hex_b9.hex_f4.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_sup_isotropic_of_dual_pairing_2a270cbb7c75
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mem_sup_isotropic_of_dual_pairing_2a270cbb7c75
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:59:59.944528+00:00
-- url     : https://prove2.me/theorems/b9f45c2b-b4a0-50ee-85a3-1f51c2fa2c90
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mem sup isotropic of dual pairing 2a270cbb7c75: P2 M Formalism Main Notions Bridge Lemma  mem sup isotropic of dual pairing 2a270cbb7c75
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mem sup isotropic of dual pairing 2a270cbb7c75 construction uses the P2 M Formalism Main Notions Bridge Lemma  mem sup isotropic of dual pairing 2a270cbb7c75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L113-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L113-L185

import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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
variable {D : D7} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (Λ : LatV D)
include he

theorem P2M_Formalism_MainNotions_BridgeLemma__mem_sup_isotropic_of_dual_pairing_2a270cbb7c75 (hΛ : Submodule.IsLattice D.host.E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ)
    (y : (hS D).V)
    (hy : ∀ m ∈ Λ ⊓ toO (hS D) (orth (hS D) (Xsp (lf D F0))), (hS D).hT m y ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) :
    y ∈ Λ ⊔ toO (hS D) (Xsp (lf D F0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mem_sup_isotropic_of_dual_pairing» := P2M_Formalism_MainNotions_BridgeLemma__mem_sup_isotropic_of_dual_pairing_2a270cbb7c75
