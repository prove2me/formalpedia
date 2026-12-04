-- Prove2me | Theorems.hex_90.hex_c9.Thm_GlobalTheory_SplitCentral_finMat_scalar
-- name    : GlobalTheory.SplitCentral.finMat_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:48:34.652242+00:00
-- url     : https://prove2.me/theorems/90c96a82-b706-5ef5-9a14-07c1256a0037
-- title:
--   Split Central: fin Mat scalar
-- statement:
--   The Split Central construction uses the fin Mat scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L97-L101

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCentral

theorem GlobalTheory.SplitCentral.finMat_scalar {D : D7} {V : HSp D} (α ζ : GA D V) (u : Formalism.L2.Theta.AE D)
    (hmt : Formalism.L2.Theta.mt V ζ = u • (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Theta.AE D))) :
    finMat D.sp.cm.sig V.gram (α * ζ : GA D V) = finPart D u • finMat D.sp.cm.sig V.gram α := by sorry
