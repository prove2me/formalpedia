-- Prove2me | Theorems.hex_52.hex_74.Thm_P2M_Formalism_MainNotions_BridgeLemma__exists_smul_mem_orthLattice_f4e58f3b7380
-- name    : P2M_Formalism_MainNotions_BridgeLemma__exists_smul_mem_orthLattice_f4e58f3b7380
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:43.009713+00:00
-- url     : https://prove2.me/theorems/52749890-5272-5ed4-9b57-d7d09ca4591f
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  exists smul mem orth Lattice f4e58f3b7380: P2 M Formalism Main Notions Bridge Lemma  exists smul mem orth Lattice f4e58f3b7380
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  exists smul mem orth Lattice f4e58f3b7380 construction uses the P2 M Formalism Main Notions Bridge Lemma  exists smul mem orth Lattice f4e58f3b7380 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L73-L78

import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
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
include he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__exists_smul_mem_orthLattice_f4e58f3b7380 (hΛ : Submodule.IsLattice D.host.E Λ) (x : (D.sp.X 0).V) :
    ∃ c : 𝓞 D.host.E, c ≠ 0 ∧ c • x ∈ L0X D Λ (lf D F0) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«exists_smul_mem_orthLattice» := P2M_Formalism_MainNotions_BridgeLemma__exists_smul_mem_orthLattice_f4e58f3b7380
