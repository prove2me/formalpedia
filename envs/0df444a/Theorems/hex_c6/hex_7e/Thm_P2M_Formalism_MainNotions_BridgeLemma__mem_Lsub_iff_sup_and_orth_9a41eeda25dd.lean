-- Prove2me | Theorems.hex_c6.hex_7e.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_Lsub_iff_sup_and_orth_9a41eeda25dd
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mem_Lsub_iff_sup_and_orth_9a41eeda25dd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:53:38.544053+00:00
-- url     : https://prove2.me/theorems/c67ea6d9-1338-59a2-87f0-f80e6dc107f4
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mem Lsub iff sup and orth 9a41eeda25dd: P2 M Formalism Main Notions Bridge Lemma  mem Lsub iff sup and orth 9a41eeda25dd
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mem Lsub iff sup and orth 9a41eeda25dd construction uses the P2 M Formalism Main Notions Bridge Lemma  mem Lsub iff sup and orth 9a41eeda25dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L37-L50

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

theorem P2M_Formalism_MainNotions_BridgeLemma__mem_Lsub_iff_sup_and_orth_9a41eeda25dd {v : (hS D).V} : v ∈ Lsub Λ (lf D F0) ↔
    v ∈ Λ ⊔ toO (hS D) (Xsp (lf D F0)) ∧ v ∈ orth (hS D) (Xsp (lf D F0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mem_Lsub_iff_sup_and_orth» := P2M_Formalism_MainNotions_BridgeLemma__mem_Lsub_iff_sup_and_orth_9a41eeda25dd
