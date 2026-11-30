-- Prove2me | Theorems.hex_5e.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_isLattice_dual
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.isLattice_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:33.692322+00:00
-- url     : https://prove2.me/theorems/5e78d569-073c-5dd0-8f5f-f55e27c7418f
-- title:
--   Fr: is Lattice dual
-- statement:
--   The Fr construction uses the is Lattice dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L45-L62

import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.isLattice_dual (S : HSpace E) (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L)
    (hint : L ≤ Formalism.HermitianLatticesTheory.dual S.hT L) (T : ℕ) (hT : T ≠ 0)
    (hTd : ∀ x ∈ Formalism.HermitianLatticesTheory.dual S.hT L, (T : E) • x ∈ L) : Submodule.IsLattice E (Formalism.HermitianLatticesTheory.dual S.hT L) := by sorry
