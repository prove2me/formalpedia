-- Prove2me | Theorems.hex_88.hex_dc.Thm_WeilConjectures_Etale_leftAdjFreeIso_comp
-- name    : WeilConjectures.Etale.leftAdjFreeIso_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:39.484594+00:00
-- url     : https://prove2.me/theorems/88dc2fde-de89-5b70-9b63-7ceab37ebd30
-- title:
--   The free sheaf isomorphism of a left adjoint is compatible with composition
-- statement:
--   Let $\Phi_1:\mathcal C_2\to\mathcal C_1$, $\Phi_2:\mathcal C_3\to\mathcal C_2$ and $\Phi:\mathcal C_3\to\mathcal C_1$ be continuous functors between sites (objects in universe $u+1$, sheaves of abelian groups in $u+1$) with $\varepsilon:\Phi_1\circ\Phi_2\cong\Phi$, and $L_1,L_2,L$ left adjoints of the corresponding pushforwards of sheaves. For an object $W$ of $\mathcal C_3$, the isomorphism $L\,\mathbb Z[W]\cong\mathbb Z[\Phi W]$ equals the composite of the comparison $L\cong L_1L_2$, $L_1$ of $L_2\mathbb Z[W]\cong\mathbb Z[\Phi_2W]$, $L_1\mathbb Z[\Phi_2W]\cong\mathbb Z[\Phi_1\Phi_2W]$, and the map of free sheaves induced by $\varepsilon_W$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_64.hex_ea.Def_WeilConjectures_Etale_FreeIsoCoherence
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C₁ : Type (u + 1)} [Category.{u} C₁] (J₁ : GrothendieckTopology C₁)
  {C₂ : Type (u + 1)} [Category.{u} C₂] (J₂ : GrothendieckTopology C₂)
  {C₃ : Type (u + 1)} [Category.{u} C₃] (J₃ : GrothendieckTopology C₃)
  [HasSheafify J₁ Ab.{u + 1}] [HasSheafify J₂ Ab.{u + 1}] [HasSheafify J₃ Ab.{u + 1}]
  (Φ₁ : C₂ ⥤ C₁) (Φ₂ : C₃ ⥤ C₂) (Φ : C₃ ⥤ C₁)
  [Φ₁.IsContinuous J₂ J₁] [Φ₂.IsContinuous J₃ J₂] [Φ.IsContinuous J₃ J₁]
  (ε : Φ₂ ⋙ Φ₁ ≅ Φ)
  {L₁ : Sheaf J₂ Ab.{u + 1} ⥤ Sheaf J₁ Ab.{u + 1}}
  (adj₁ : L₁ ⊣ Φ₁.sheafPushforwardContinuous Ab.{u + 1} J₂ J₁)
  {L₂ : Sheaf J₃ Ab.{u + 1} ⥤ Sheaf J₂ Ab.{u + 1}}
  (adj₂ : L₂ ⊣ Φ₂.sheafPushforwardContinuous Ab.{u + 1} J₃ J₂)
  {L : Sheaf J₃ Ab.{u + 1} ⥤ Sheaf J₁ Ab.{u + 1}}
  (adj : L ⊣ Φ.sheafPushforwardContinuous Ab.{u + 1} J₃ J₁)

theorem WeilConjectures.Etale.leftAdjFreeIso_comp (W : C₃) :
    (leftAdjFreeIso J₁ J₃ Φ adj W).hom =
      (compIso J₁ J₂ J₃ Φ₁ Φ₂ Φ ε adj₁ adj₂ adj).inv.app _ ≫
        L₁.map (leftAdjFreeIso J₂ J₃ Φ₂ adj₂ W).hom ≫
          (leftAdjFreeIso J₁ J₂ Φ₁ adj₁ (Φ₂.obj W)).hom ≫
            (freeSheafFunctor J₁).map (ε.hom.app W) := by sorry
