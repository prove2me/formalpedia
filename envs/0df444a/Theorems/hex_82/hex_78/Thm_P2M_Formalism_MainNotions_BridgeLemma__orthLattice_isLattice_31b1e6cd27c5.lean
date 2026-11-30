-- Prove2me | Theorems.hex_82.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isLattice_31b1e6cd27c5
-- name    : P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isLattice_31b1e6cd27c5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:53:21.480747+00:00
-- url     : https://prove2.me/theorems/8278609e-9a94-5a7c-ab2f-749467605744
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  orth Lattice is Lattice 31b1e6cd27c5: P2 M Formalism Main Notions Bridge Lemma  orth Lattice is Lattice 31b1e6cd27c5
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  orth Lattice is Lattice 31b1e6cd27c5 construction uses the P2 M Formalism Main Notions Bridge Lemma  orth Lattice is Lattice 31b1e6cd27c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L82-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L82-L109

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

theorem P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isLattice_31b1e6cd27c5 (hΛ : Submodule.IsLattice D.host.E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ) :
    Submodule.IsLattice D.host.E (L0X D Λ (lf D F0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«orthLattice_isLattice» := P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isLattice_31b1e6cd27c5
