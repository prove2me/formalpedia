-- Prove2me | Theorems.hex_d1.hex_bc.Thm_GlobalTheory_TorRef_sysEx_of_pol
-- name    : GlobalTheory.TorRef.sysEx_of_pol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:19:49.823543+00:00
-- url     : https://prove2.me/theorems/d1bc9687-e131-5f51-9f26-bb284c44e162
-- title:
--   Tor Ref: sys Ex of pol
-- statement:
--   The Tor Ref construction uses the sys Ex of pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SysExOfPol.lean#L123-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SysExOfPol.lean#L123-L141

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.sysEx_of_pol (hD : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H) (c : Coeff l),
      IsDedFrac (algebraMap (𝓞 c.F) c.F))
    (hSt : PolStableSt) (hTr : PolTransSt) (hSu : PolSuppSt) (hArc : PolArcSt) (hHo : HorizSt) (hDe : PolDescSt)
    (hEx : PolExSt) : SysExSt := by sorry
