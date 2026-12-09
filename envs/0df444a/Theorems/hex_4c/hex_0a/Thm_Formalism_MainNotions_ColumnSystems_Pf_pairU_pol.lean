-- Prove2me | Theorems.hex_4c.hex_0a.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairU_pol
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pairU_pol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:31:06.012766+00:00
-- url     : https://prove2.me/theorems/4c0ade46-d3a2-5d3e-8a92-fc7bfb1f8c35
-- title:
--   Pf: pair U pol
-- statement:
--   The Pf construction uses the pair U pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L68-L79

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {O : Type} [CommRing O] [IsDomain O] {s r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.pairU_pol (K : Type) [CommRing K] [Nontrivial K] (S : SegData s) (l : Fin S.t) :
    pairU K r S l ∈ Pol K r (fun a : Fin (2 * s + 1) =>
      if a.val = 2 * (S.sigma + l.val) ∨ a.val = 2 * (S.sigma + l.val) + 1 then 1 else 0) := by sorry
