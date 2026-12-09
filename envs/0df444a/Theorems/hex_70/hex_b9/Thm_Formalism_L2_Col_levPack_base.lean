-- Prove2me | Theorems.hex_70.hex_b9.Thm_Formalism_L2_Col_levPack_base
-- name    : Formalism.L2.Col.levPack_base
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:01:50.574092+00:00
-- url     : https://prove2.me/theorems/70b92607-2288-564a-bba2-577b4cc4dcd6
-- title:
--   Col: lev Pack base
-- statement:
--   The Col construction uses the lev Pack base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualEqStd.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualEqStd.lean#L33-L41

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
variable (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)

theorem Formalism.L2.Col.levPack_base (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
    (hK : LocalLevelIsKOneAtT hc u Λ) (H : HCrd Pr n fun c => (s c).1.L) (pb : 𝓞 X.E)
    (hpb : algebraMap (𝓞 X.E) X.E pb = star (algebraMap (𝓞 X.E) X.E (Pr.piT u))) :
    (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.Lb ⊔ Ideal.span {pb} • Submodule.span (𝓞 X.E)
      (dualSet (hc.sig : X.E →+* X.E) H.J (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.Lb) = stdLat X.E H.n' := by sorry
