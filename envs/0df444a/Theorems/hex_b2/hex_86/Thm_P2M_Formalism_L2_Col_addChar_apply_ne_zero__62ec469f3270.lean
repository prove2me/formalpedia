-- Prove2me | Theorems.hex_b2.hex_86.Thm_P2M_Formalism_L2_Col_addChar_apply_ne_zero__62ec469f3270
-- name    : P2M_Formalism_L2_Col_addChar_apply_ne_zero__62ec469f3270
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:10.5559+00:00
-- url     : https://prove2.me/theorems/b286b43b-c7bc-5753-9d09-35a9aaf07d23
-- title:
--   P2 M Formalism L2 Col add Char apply ne zero  62ec469f3270: P2 M Formalism L2 Col add Char apply ne zero  62ec469f3270
-- statement:
--   The P2 M Formalism L2 Col add Char apply ne zero  62ec469f3270 construction uses the P2 M Formalism L2 Col add Char apply ne zero  62ec469f3270 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FrameEntryAuxiliarySuperdiagonal.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FrameEntryAuxiliarySuperdiagonal.lean#L105-L108

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_51.hex_78.Def_Formalism_LocalToGlobal_Columns_FrameEntryAuxiliarySuperdiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem P2M_Formalism_L2_Col_addChar_apply_ne_zero__62ec469f3270 {A : Type} [AddGroup A] (ψ : AddChar A K) (a : A) : ψ a ≠ 0 := by sorry

alias «Formalism».«L2».«Col».«addChar_apply_ne_zero'» := P2M_Formalism_L2_Col_addChar_apply_ne_zero__62ec469f3270
