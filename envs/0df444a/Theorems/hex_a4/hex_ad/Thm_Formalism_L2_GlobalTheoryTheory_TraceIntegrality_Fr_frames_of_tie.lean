-- Prove2me | Theorems.hex_a4.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_frames_of_tie
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.frames_of_tie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:32.833145+00:00
-- url     : https://prove2.me/theorems/a4ad038e-d8b1-5fcc-a357-9be09054be63
-- title:
--   Fr: frames of tie
-- statement:
--   The Fr construction uses the frames of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L86-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L86-L141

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.frames_of_tie {hc : CMData F E} {S : HSpace E} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    {U : Subgroup (GL (Fin S.rank) (E ⊗[F] Af F))} {cls : Type} {stab : cls → Type} [∀ c, Group (stab c)]
    {lat : cls → Submodule (𝓞 E) S.V} (X : ClassTie hc S Lb U stab lat)
    (hLbd : IsLat (dualL hc S Lb)) (hΔ : ∀ c, Submodule.IsLattice E (Formalism.HermitianLatticesTheory.dual S.hT (lat c)))
    (M : ℕ) (hM : M ≠ 0) (hgen : GenMod (dualL hc S Lb) M)
    (hU : ∀ k : GL (Fin S.rank) 𝒜, k ∈ UAf hc S →
      (∀ u, u ∈ hat F Lb ↔ (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u ∈ hat F Lb) →
      (∀ u ∈ hat F (dualL hc S Lb), ∃ z ∈ hat F (dualL hc S Lb),
        (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u - u = (M : 𝒜) • z) → k ∈ U) :
    ∃ e : cls → Fin S.rank → S.V, (∀ c a, e c a ∈ Formalism.MainNotions.flipTwoThree.dualSub S (lat c)) ∧
      ∀ c c', Formalism.MainNotions.flipTwoThree.SameCls S M (lat c) (lat c') (e c) (e c') → c = c' := by sorry
