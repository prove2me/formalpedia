-- Prove2me | Theorems.hex_cb.hex_0f.Thm_P2M_Formalism_MainNotions_BridgeLemma__Lsub_eq_of_latticeWithZ_eq_d9ff909d5ecc
-- name    : P2M_Formalism_MainNotions_BridgeLemma__Lsub_eq_of_latticeWithZ_eq_d9ff909d5ecc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:20.424918+00:00
-- url     : https://prove2.me/theorems/cb0f5657-d3da-5f51-9d38-e45a83b377ca
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  Lsub eq of lattice With Z eq d9ff909d5ecc: P2 M Formalism Main Notions Bridge Lemma  Lsub eq of lattice With Z eq d9ff909d5ecc
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  Lsub eq of lattice With Z eq d9ff909d5ecc construction uses the P2 M Formalism Main Notions Bridge Lemma  Lsub eq of lattice With Z eq d9ff909d5ecc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExistsDecompOrthIsotropicPlus.lean#L63-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExistsDecompOrthIsotropicPlus.lean#L63-L86

import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Definitions.hex_f9.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsDecompOrthIsotropicPlus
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (hT : Tu D u ≠ 0) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include hT he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__Lsub_eq_of_latticeWithZ_eq_d9ff909d5ecc (Λ₁ Λ₂ : LatV D) (h : latticeWithZ D F0 Λ₁ = latticeWithZ D F0 Λ₂) :
    Lsub Λ₁ (lf D F0) = Lsub Λ₂ (lf D F0) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«Lsub_eq_of_latticeWithZ_eq» := P2M_Formalism_MainNotions_BridgeLemma__Lsub_eq_of_latticeWithZ_eq_d9ff909d5ecc
