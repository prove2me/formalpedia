-- Prove2me | Theorems.hex_48.hex_d9.Thm_Formalism_L2_Ker_levelChar_apply_coe
-- name    : Formalism.L2.Ker.levelChar_apply_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:55:12.448438+00:00
-- url     : https://prove2.me/theorems/48d964a6-95f2-59ed-83a7-70273cd2559f
-- title:
--   Ker: level Char apply coe
-- statement:
--   The Ker construction uses the level Char apply coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ModulusDivPrimePowIntegralBad.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ModulusDivPrimePowIntegralBad.lean#L95-L98

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Definitions.hex_04.hex_38.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ModulusDivPrimePowIntegralBad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col

theorem Formalism.L2.Ker.levelChar_apply_coe {E K : Type} [Field E] [NumberField E] [Field K] {n : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
    (Λ : LevFam E K n SG) (x : ↥Λ.grp) :
    ((Λ.chr x : Kˣ) : K) = ∏ w, (((Λ w).lam ⟨x.1 w, x.2 w (Set.mem_univ w)⟩ : Kˣ) : K) := by sorry
